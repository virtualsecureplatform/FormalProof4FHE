module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectInputs

@[expose] public section
/-! Preserve the submitted switching packet and its dimensions at each internal block up to the schedule borrow. -/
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
def keyRegion (solo : Bool) :=
  if solo then inInterval throughSingle 284 else inInterval throughBatch 371

theorem Storage.key_live (safe : Storage lib) (start : KeyFrame solo k origin)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Before lib (keySite solo).path.method j origin mem) (point : keyRegion solo j = true) :
    LiveDimensions solo k origin mem := by
  cases solo with
  | true =>
    apply frame_inside seen point single_guard.1 (by decide) (by decide)
      (fun _ _ => safe.single_loaded start std read)
    intro pc m m' live prior tr earlier
    obtain ⟨_,arg⟩ := earlier.transcript start
    exact earlier.saved_all (safe.guarded_step rfl tr
      (List.all_eq_true.mp single_guard.2 _ live) (single_loans safe prior arg))
  | false =>
    apply frame_inside seen point batch_guard.1 (by decide) (by decide)
      (fun _ _ => Fresh.batch_dimensions start std)
    intro pc m m' live prior tr earlier
    obtain ⟨_,arg⟩ := earlier.transcript start
    exact earlier.saved_all (safe.guarded_step rfl tr
      (List.all_eq_true.mp batch_guard.2 _ live) (batch_loans safe prior arg (by decide)))

theorem KeyOrigin.packet_live (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (reach : Reach lib pick entry (keySite solo).path.method x mem xs ans y a)
    (one : solo = true → k = 1)
    (prior : Before lib (keySite solo).path.method j (enter (keySite solo).path.method mem xs) after)
    (point : keyRegion solo j = true) : KeyPacket entry.api packet after := by
  obtain ⟨start,data⟩ := init.frame reach one
  exact data.saved (init.storage.key_live start std read prior point).inputs

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
