module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterTest

@[expose] public section
/-! Verify the iterator rank up to a bound on its value at the seed block. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}
variable {it : DigestIter} {addr : Addr}

theorem LoopEdge.iterCheck (edge : LoopEdge lib origin it.loop src dst mem after part part') :
    it.check src dst = true :=
  edge.toOnEdge.allowed it.loop.valid.1 it.certified.1

theorem IterMethods.preserved (methods₀ : IterMethods lib)
    (edge : OnEdge lib it.loop.method src dst mem after)
    (live : it.Left mem r) (active : it.active src = true)
    (ok : (shieldBlock [it.slot] it.loop.method src &&
      (mutableAt it.loop.method src).all List.isEmpty) = true) :
    it.Left after r := by
  obtain ⟨safe,none⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,j,n,held,le⟩ := live
  have saved := shield_transition edge.transition (methods₀.active it _ active)
    methods₀.clean (no_loans none) safe
  exact ⟨a,j,n,(saved.slot List.mem_cons_self).trans held,le⟩

def DigestIter.Seeded (lib : Imports S) (origin : Heap) (it : DigestIter) :=
  ∀ {mem after}, Before lib it.loop.method it.seed origin mem →
    Transition lib it.loop.method it.seed mem after → it.Left after 32

theorem IterMethods.proof (methods₀ : IterMethods lib)
    (seeded : it.Seeded lib origin) :
    LoopBound.Proved lib origin it.loop it.bound := by
  constructor
  · intro src dst m t edge
    have loc := edge.iterCheck
    simp only [DigestIter.check,edge.here,edge.next,beq_iff_eq] at loc
    subst src
    exact seeded edge.history edge.transition
  · intro src dst m t r edge
    have loc := edge.iterCheck
    rw [DigestIter.check,edge.here,edge.next] at loc
    contradiction
  · intro src dst m t r edge live
    have loc := edge.iterCheck
    simp only [DigestIter.check,edge.here,edge.next,beq_iff_eq] at loc
    subst src
    exact methods₀.step edge.transition live
  · intro src dst m t r edge live
    have loc := edge.iterCheck
    simp only [DigestIter.check,edge.here,edge.next,Bool.and_eq_true,beq_iff_eq] at loc
    obtain ⟨rfl,rfl⟩ := loc
    exact methods₀.test_pass edge.toOnEdge live
  all_goals
    intro src dst m t r edge live
    have loc := edge.iterCheck
    rw [DigestIter.check,edge.here,edge.next] at loc
    exact methods₀.preserved edge.toOnEdge live (by simp [DigestIter.active,edge.here]) loc

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
