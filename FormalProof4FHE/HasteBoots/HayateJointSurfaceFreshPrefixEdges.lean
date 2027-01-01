module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPrefixPresence

@[expose] public section
/-! Both v17 layout tests take the lift branch for the supplied nonempty row count. -/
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

theorem RotationOrigin.first_lift (init : RotationOrigin lib entry (some n))
    (methods : PrefixReaders lib)
    (visit : VisitedFrame lib pick entry fuel depth 7 x mem xs post ans y a ps)
    (tested : Occurs ps 344 p) : p.next = some 347 := by
  have run := visit.2.2.2
  obtain ⟨q,seen,after,_⟩ := tested.previous (j := 341) run early_unique
    (by decide) (by decide) rfl
  obtain ⟨r,asked,before,_⟩ := seen.previous (j := 337) run early_unique
    (by decide) (by decide) rfl
  have origin := (init.frame (v := .general17) visit.1).existing
    (rotation_saved (v := .general17) init.storage init.host (asked.prefix_run run)
      (by decide +kernel))
  obtain ⟨ev,read,_⟩ := read_only_call methods.early (asked.valid run) asked.pc
    (d := 446) (fn := 129) rfl
  obtain ⟨_,args⟩ := prepared_at (asked.valid run) asked.pc read.event
  have rows := origin.early args read.value
  obtain ⟨e,present,_⟩ := read_only_call methods.present (seen.valid run) seen.pc
    (d := 444) (fn := 130) rfl
  obtain ⟨_,query⟩ := prepared_at (seen.valid run) seen.pc present.event
  have yes := rowsPresent_result (n := n) query (by rw [←before,read.stored,rows]) present.value
  exact early_enabled (tested.valid run) tested.pc (by rw [←after,present.stored,yes])

theorem RotationOrigin.second_lift (init : RotationOrigin lib entry (some n))
    (layouts : LayoutMethods lib)
    (visit : VisitedFrame lib pick entry fuel depth 7 x mem xs post ans y a ps)
    (tested : Occurs ps 452 p) : p.next = some 458 := by
  have run := visit.2.2.2
  obtain ⟨q,seen,after,_⟩ := tested.previous (j := 445) run (rotation_unique .general17)
    (by decide) (by decide) rfl
  obtain ⟨ev,read,_⟩ := read_only_call (layouts.rows 7 445 rfl) (seen.valid run) seen.pc
    (d := 617) (fn := 129) rfl
  obtain ⟨_,args⟩ := prepared_at (seen.valid run) seen.pc read.event
  have rows := (init.at_query (v := .general17) visit seen).response (v := .general17)
    args read.value
  exact examined_rows (v := .general17) (num := some n) (tested.valid run) tested.pc
    (by change p.mem (.localSlot 617) = _; rw [←after,read.stored,rows])

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
