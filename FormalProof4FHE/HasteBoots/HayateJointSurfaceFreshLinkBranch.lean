module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkMethods

@[expose] public section
/-! Read the mode bit from the immediately preceding foreign call on each branch. -/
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
open HayateRustCalls (Guard)
open HayateRustSimulation (Permitted)
open HayateRustMir (Block)
variable {g : Guard} {u : Block} {D : Type} {mark : D}
variable {back : Incoming} {onGuard : Guard → Bool} {yes no : Nat}
theorem mode_edge (reader : ReadOnlyAt lib i j classicalReply)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (tested : Occurs ps dst p) (cert : uniqueFrom i back = true)
    (nz : dst ≠ 0) (edge : back dst = some j) (pc : Loop.producer i j = some (d,fn))
    (chosen : observedNext lib i dst (replace p.mem (.localSlot d) (.bits 1)) p.start fuel depth =
      some (some yes)) :
    p.next = some yes := by
  have run := visit.2.2.2
  obtain ⟨q,seen,after,_⟩ := tested.previous run cert visit.2.1.top nz edge
  obtain ⟨_,read,_⟩ := read_only_call reader (seen.valid run) seen.pc pc
  have live : p.mem (.localSlot d) = .bits 1 := by
    rw [←after,read.stored]
    exact Option.some.inj read.value.symm
  have valid := tested.valid run
  have observed : observedNext lib i dst p.mem p.start fuel depth = some p.next := by
    rw [←tested.pc]
    simp only [observedNext,valid.hit,Option.bind_eq_bind,Option.bind_some,
      valid.executed,pure]
  rw [←overwrite live] at observed
  exact Option.some.inj (observed.symm.trans chosen)

theorem fork_edge (reader : ReadOnlyAt lib 81 2 classicalReply)
    (visit : VisitedFrame lib pick entry fuel depth 81 x mem xs post ans y a ps)
    (tested : Occurs ps 4 p) : p.next = some 5 :=
  mode_edge (yes := _) reader visit tested (back := fun k => if k = 4 then some 2 else none)
    (by decide +kernel) (by decide) rfl (d := 10) (fn := 1484) (by decide +kernel) (by rfl)

theorem close_edge (reader : ReadOnlyAt lib 71 0 classicalReply)
    (visit : VisitedFrame lib pick entry fuel depth 71 x mem xs post ans y a ps)
    (tested : Occurs ps 2 p) : p.next = some 3 :=
  mode_edge (yes := _) reader visit tested (back := fun k => if k = 2 then some 0 else none)
    (by decide +kernel) (by decide) rfl (d := 3) (fn := 1484) (by decide +kernel) (by rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
