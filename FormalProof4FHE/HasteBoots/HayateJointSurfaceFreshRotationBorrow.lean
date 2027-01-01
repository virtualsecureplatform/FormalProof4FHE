module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationHeight

@[expose] public section
/-! Prove rotation dimensions and the Lift row count immediately before the deferred root borrow. -/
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
variable {ad : StatementAdapters}
open Parents (Prepared)
open HayateRustUllbcStore (away)
structure RotationBorrow (v : Entry) (k : Nat) (mem : Heap) : Prop where
  ready : RotationReady v k mem mem
  height : mem (.localSlot (heightSlot v)) = .bits 8

theorem RotationBorrow.kept (has : RotationBorrow v k mem)
    (held : Loop.Wiring.Kept (watchHeight v) mem after) : RotationBorrow v k after :=
  ⟨has.ready.kept (held.thin (by intro i h; exact List.mem_cons_of_mem _ h)),
    (held.slot_eq List.mem_cons_self).trans has.height⟩

theorem RotationNumbers.height (nums : RotationNumbers lib pick entry k)
    (init : RotationOrigin lib entry (some 8)) (adapters : LayoutMethods lib)
    (safe : ReadOnly lib)
    (visit : VisitedFrame lib pick entry fuel depth (role true v) x mem xs post ans y a ps)
    (root : Occurs ps (rootBorrow true v true).path.borrow r) : RotationBorrow v k r.mem := by
  have top : role true v < count := by cases v <;> decide
  have run := visit.2.2.2
  obtain ⟨back,span,clearPath⟩ := height_paths v
  obtain ⟨u,_,first,_,_,kept⟩ := retained_interval run root span top (by cases v <;> rfl)
    (keep := watchHeight v)
    (fun _ _ _ h step => layout_kept adapters safe step (List.all_eq_true.mp clearPath _ h))
  obtain ⟨p,examined,toStart,_⟩ := first.previous (j := (rotationPath v).examine)
    run back top (by cases v <;> decide) (by simp [heightPrior])
  obtain ⟨t,asked,toTest,_⟩ := examined.previous (j := (rotationPath v).query) run
    (rotation_unique v) top (by cases v <;> decide) (by cases v <;> rfl)
  have ready := nums.query init visit asked
  have reader := adapters.rows (role true v) (rotationPath v).query (by cases v <;> rfl)
  obtain ⟨e,read,_⟩ := read_only_call reader (asked.valid run) asked.pc
    (d := (rotationPath v).slot) (fn := 129) (by cases v <;> rfl)
  obtain ⟨_,args⟩ := prepared_at (asked.valid run) asked.pc read.event
  have exactValue := (init.at_query visit asked).response args read.value
  have result : p.mem (.localSlot (rotationPath v).slot) = rowsReply (some 8) := by
    rw [←toTest,read.stored,exactValue]
  have stored := (examined.move run).retained safe result (by cases v <;> rfl)
  rw [toStart] at stored
  obtain ⟨_,_,step⟩ := pure_step (asked.move run) reader
    (d := (rotationPath v).slot) (fn := 129) (by cases v <;> rfl)
  have called := step.kept (keep := watchRotation v)
    (by cases v <;> rfl) (by cases v <;> decide)
  rw [toTest] at called
  have check := (examined.move run).kept safe (keep := watchRotation v) (by cases v <;> rfl)
  rw [toStart] at check
  have build := layout_kept adapters safe (first.move run)
    (keep := watchRotation v) (by cases v <;> rfl)
  exact RotationBorrow.kept ⟨ready.kept ((called.trans check).trans build),
    layout_height adapters (first.move run) stored⟩ kept

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
