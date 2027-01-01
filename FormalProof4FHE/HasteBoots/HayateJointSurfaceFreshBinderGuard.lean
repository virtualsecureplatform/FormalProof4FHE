module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBinderDigits

@[expose] public section
/-! Use the successful branch to pin down the fourteen direct switching coefficients. -/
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
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
open Loop (signal unequal Word)
open Loop.Wiring (taken)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {l : Nat}
theorem binder_arguments (std : PreludeMethods lib radix other)
    (setup : BinderSetup 3 origin) (slice : BinderSlice 7 n origin)
    (prior : Before lib 58 21 origin after) :
    after (.localSlot 27) = .bits n ∧ after (.localSlot 18) = .bits 13 := by
  obtain ⟨m,early,late⟩ := (prior.walk
    (pcs := [0,2,4,5] ++ [8,12,14,15,17]) in_binder.1 (by decide) rfl).split
  obtain ⟨a,ref,out,load⟩ := setup
  have saved := early.kept (keep := [3]) std.safe (by decide +kernel)
  obtain ⟨m₁,start,rest⟩ := late.uncons
  obtain ⟨m₂,branch,rest⟩ := rest.uncons
  obtain ⟨m₃,tag,rest⟩ := rest.uncons
  obtain ⟨m₄,read,last⟩ := rest.uncons
  have count := binder_digits start std ⟨a,(saved.slot_eq (by decide)).trans ref,out,
    (saved.load (a₀ := switchingConfig a) out).trans load⟩
  have result := binder_read read
    (tag.retained std.safe (binder_branch branch count) (by decide +kernel))
  obtain ⟨p,source⟩ := slice
  have kept := (early.append (.cons start (.cons branch (.cons tag (.cons read (.nil _)))))).kept
    (keep := [7]) std.safe (by decide +kernel)
  exact ⟨binder_len last.single std ⟨p,(kept.slot_eq (by decide)).trans source⟩,
    last.single.retained std.safe result (by decide +kernel)⟩

theorem binder_length (boundary : Cells.Boundary lib) (std : PreludeMethods lib radix other)
    (visit : VisitedFrame lib pick entry fuel depth 58 x mem xs post ans y a ps)
    (setup : BinderSetup 3 (enter 58 mem xs)) (slice : BinderSlice 7 n (enter 58 mem xs))
    (bound : n < 2^64) : n = 14 := by
  have order := frame_plan (plan := inputBind.transcript) boundary visit
    (fun h => inputBind.order h)
  obtain ⟨q,seen⟩ := planned_visit visit order rfl in_binder.2
  have prior := seen.prefix_run visit.2.2.2
  obtain ⟨_,past,edge⟩ := step_back (j := 21) prior
    (Bool.and_eq_true_iff.mp in_binder.1).1 (by decide) (by decide) rfl
  obtain ⟨len,digits⟩ := binder_arguments std setup slice past
  exact edge.compare (by decide) rfl bound (by decide) (binder_signal len digits)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
