module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPrefixEdges

@[expose] public section
/-! Restrict the branch tests in the lowered journal using actual ULLBC successors. -/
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

theorem lift_failures (hit : g ∈ (methods 7).tests) :
    Caller.prefixed.lifting g = true ∨ (g.src = 345 ∧ g.dst = 349) ∨
      (g.src = 453 ∧ g.dst = 460) := by
  rw [(compiled_methods 7).tests] at hit
  have check : (library 7).guards.all (fun g => Caller.prefixed.lifting g ||
      (g.src == 345 && g.dst == 349) || (g.src == 453 && g.dst == 460)) = true := by
    decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc] using
    List.all_eq_true.mp check g hit

theorem lift_probes (hit : u ∈ (methods 7).blocks) :
    (u.probe = 345 → u.number = 344) ∧ (u.probe = 453 → u.number = 452) := by
  have check : (methods 7).blocks.all (fun u =>
      decide (u.probe = 345 → u.number = 344) &&
      decide (u.probe = 453 → u.number = 452)) = true := by decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp check u hit

theorem RotationOrigin.lift_tests (init : RotationOrigin lib entry (some n))
    (early : PrefixReaders lib) (layouts : LayoutMethods lib)
    (visit : VisitedFrame lib pick entry fuel depth 7 x mem xs post ans y a ps)
    (member : p ∈ ps) (hit : Tick.test g ∈ p.notes 7 mark) :
    Caller.prefixed.lifting g = true := by
  obtain ⟨test,src,dst⟩ := test_edge hit
  have valid := Occurs.valid (p := p) (j := p.number) ⟨member,rfl⟩ visit.2.2.2
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have probes := lift_probes (List.mem_of_find?_eq_some valid.project)
  rcases lift_failures test with ok | ⟨one,no⟩ | ⟨two,no⟩
  · exact ok
  · have selected := init.first_lift early visit
      (p := p) ⟨member,aligned.trans (probes.1 (src.symm.trans one))⟩
    rw [selected] at dst
    exact False.elim (by have := no.symm.trans dst; contradiction)
  have selected := init.second_lift layouts visit
    (p := p) ⟨member,aligned.trans (probes.2 (src.symm.trans two))⟩
  rw [selected] at dst
  exact False.elim (by have := no.symm.trans dst; contradiction)

theorem RotationOrigin.prefixed_route {T : Type}
    {machine : Imports (Erasure.State α T)} {point : Decode α (Erasure.State α T)}
    {input : Input α (Erasure.State α T)}
    (init : RotationOrigin machine input (some n)) (boundary : Cells.Boundary machine)
    (early : PrefixReaders machine) (layouts : LayoutMethods machine) :
    PrefixRoute machine point input := by
  intro fuel depth x mem xs post ans y a path visit
  have run := visit.2.2.2
  have steps := visit.2.1.walk boundary.cleanup.safe visit.2.2.1 run (by
    intro p member
    obtain ⟨before,rest,eq⟩ := List.append_of_mem member
    exact boundary.changes.safe (Loop.at_tail run eq).1) (markAt point 7 a)
  have seen := HayateRustSimulation.accepting ⟨a,x,x⟩ (compiled_methods 7).clean steps
    (onGuard := Caller.prefixed.lifting) (by
      intro g test
      obtain ⟨p,member,hit⟩ := List.mem_flatMap.mp test
      exact init.lift_tests early layouts visit member hit)
  unfold HayateRustSimulation.active at seen
  rw [(compiled_methods 7).control,(compiled_methods 7).tests] at seen
  exact Caller.prefixed.routed seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
