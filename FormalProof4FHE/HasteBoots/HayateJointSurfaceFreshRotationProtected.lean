module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationRegions

@[expose] public section
/-! Keep the setup reference and dimension words live through mutable receivers and box writes. -/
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
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
set_option maxHeartbeats 25000000 in
theorem prefix_boxes_away (member : d ∈ watchRotation .general17) : clearBoxes d := by
  change d ∈ [37,48,11] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> unfold clearBoxes <;> decide +kernel

theorem RotationReady.step (ready : RotationReady v k origin mem)
    (host : Parents.Host lib) (safe : Storage lib)
    (prior : Before lib (role true v) j origin mem)
    (tr : Transition lib (role true v) j mem after) (pc : j ∈ rotationSpan v) :
    RotationReady v k origin after := by
  have code := List.all_eq_true.mp (rotation_clear v) j pc
  apply ready.slots
  intro d tracked
  cases v with
  | direct16 =>
    exact (safe.guarded_step (keep := watchRotation .direct16) (exceptions := directLoans)
      rfl tr code (fun h => direct_loans safe prior h (by decide))).slot tracked
  | batch =>
    exact (guarded_parent (keep := watchRotation .batch) host.foreign safe.clean tr
      ScheduleSite.fused.columnLoans code
      (batch_free_loans (by decide) (by decide) host.foreign prior)).slot_eq tracked
  | general17 =>
    rcases Bool.or_eq_true_iff.mp code with box | free
    · exact boxes_keep (prefix_boxes_away tracked) host.boxes host.foreign
        (by simpa using box) prior tr
    exact (guarded_parent (keep := watchRotation .general17) host.foreign safe.clean tr
      ScheduleSite.prefixed.columnLoans free
      (prefix_free_loans (by decide) host.foreign prior)).slot_eq tracked

theorem rotation_preserved (host : Parents.Host lib) (safe : Storage lib)
    (seen : Before lib (role true v) j origin after)
    (point : inInterval (rotationSpan v) (rotationPath v).query j = true)
    (start : ∀ m m', Before lib (role true v) (rotationStart v) origin m →
      Transition lib (role true v) (rotationStart v) m m' → RotationReady v k origin m') :
    RotationReady v k origin after :=
  frame_inside seen point (rotation_intervals v).1 (by cases v <;> decide)
    (rotation_intervals v).2 start
    (fun _ _ _ pc before tr ready => ready.step host safe before tr pc)

theorem fused_begin (start : Main packet api origin) (gates : GateSlice k origin 3)
    (std : PreludeMethods lib radix other) (prior : Before lib fused.id 77 origin mem)
    (tr : Transition lib fused.id 77 mem after) : RotationReady .batch k origin after := by
  have path := prior.walk (pcs := rotPath.dropLast) (back := rotPrior)
    rotPath_ok.1 (by decide) (by decide)
  exact fused_ready start gates std (path.append (rest := [77]) (.cons tr (.nil _)))

theorem prefix_begin (start : Main packet api origin) (gates : GateSlice k origin 3)
    (std : PreludeMethods lib radix other) (prior : Before lib prefixed.id 87 origin mem)
    (tr : Transition lib prefixed.id 87 mem after) : RotationReady .general17 k origin after := by
  have path := prior.walk (pcs := prePath.dropLast) (back := prePrior)
    prePath_ok.1 (by decide) (by decide)
  exact prefix_ready start gates std (path.append (rest := [87]) (.cons tr (.nil _)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
