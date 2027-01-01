module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkBranch

@[expose] public section
/-! Exclude the nonclassical edge at every occurrence of the child guards. -/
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
theorem mode_test (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (force : ∀ p, Occurs ps dst p → p.next = some yes)
    (bad : (methods i).tests.all (fun g => onGuard g ||
      (g.src == src && g.dst != nextPC (some yes))) = true)
    (probe : (methods i).blocks.all (fun u =>
      decide (u.probe = src → u.number = dst)) = true)
    (member : p ∈ ps) (hit : Tick.test g ∈ p.notes i mark) :
    onGuard g = true := by
  obtain ⟨test,fromPC,toPC⟩ := test_edge hit
  have choice := List.all_eq_true.mp bad g test
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at choice
  rcases choice with ok | ⟨eq,ne⟩
  · exact ok
  have valid := Occurs.valid (p := p) (j := p.number) ⟨member,rfl⟩ visit.2.2.2
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have pr := List.all_eq_true.mp probe p.code (List.mem_of_find?_eq_some valid.project)
  have step := force p ⟨member,aligned.trans (of_decide_eq_true pr (fromPC.symm.trans eq))⟩
  rw [step] at toPC
  exact False.elim (ne toPC)

theorem mode_accepts (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (force : ∀ p, Occurs ps dst p → p.next = some yes)
    (bad : (methods i).tests.all (fun g => onGuard g ||
      (g.src == src && g.dst != nextPC (some yes))) = true)
    (probe : (methods i).blocks.all (fun u =>
      decide (u.probe = src → u.number = dst)) = true) :
    HayateRustFlow.Accepts (HayateRustSimulation.active (methods i) onGuard)
      (HayateRustMir.events (journal i (markAt pick i a) ps)) := by
  have run := visit.2.2.2
  have steps := visit.2.1.walk boundary.cleanup.safe visit.2.2.1 run (by
    intro p member
    obtain ⟨before,rest,eq⟩ := List.append_of_mem member
    exact boundary.changes.safe (Loop.at_tail run eq).1) (markAt pick i a)
  apply HayateRustSimulation.accepting ⟨a,x,x⟩ (compiled_methods i).clean steps
  intro g test
  obtain ⟨p,member,hit⟩ := List.mem_flatMap.mp test
  exact mode_test visit force bad probe member hit

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
