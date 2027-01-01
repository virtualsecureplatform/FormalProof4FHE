module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitStages

@[expose] public section
/-! Convert the verified loop transitions to the event bound at any transcript position. -/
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

theorem LoopBound.Proved.edge (ok : Proved lib origin g v₀)
    (step : LoopEdge lib origin g src dst mem after part part')
    (allowed : LoopPart.allowed g.site src part part' = true)
    (live : v₀.atPart part mem remaining) :
    ∃ s, (if src = g.site then 1 else 0) + s ≤ remaining ∧ v₀.atPart part' after s := by
  have free (neq : (src != g.site) = true) :
      (if src = g.site then 1 else 0) + remaining ≤ remaining := by
    rw [ite_eq_right (bne_iff_ne.mp neq),Nat.zero_add]
  cases part' with
  | closed =>
    refine ⟨0,?_,trivial⟩
    rw [Nat.add_zero]
    split
    · rename_i eq
      have whereAt := step.here
      rw [eq,g.valid.2.2.2.1] at whereAt
      subst part
      obtain ⟨s,rfl,_⟩ := live
      exact Nat.succ_pos _
    exact Nat.zero_le _
  | setup =>
    cases part <;> try contradiction
    exact ⟨_,free allowed,live⟩
  | head =>
    cases part <;> try contradiction
    · exact ⟨_,free allowed,(show remaining = 32 from live).symm ▸ ok.seed step⟩
    · exact ⟨_,free allowed,ok.carry step live⟩
    exact ⟨_,free allowed,ok.back step live⟩
  | test =>
    cases part <;> try contradiction
    exact ⟨_,free allowed,ok.step step live⟩
  | ready =>
    cases part <;> try contradiction
    · exact ⟨_,free allowed,ok.accept step live⟩
    obtain ⟨s,rfl,hold⟩ := live
    exact ⟨_,free allowed,s,rfl,ok.before step hold⟩
  | past =>
    cases part <;> try contradiction
    · obtain ⟨s,rfl,hold⟩ := live
      refine ⟨s,?_,ok.charge step hold⟩
      split <;> omega
    exact ⟨_,free allowed,ok.after step live⟩

theorem LoopBound.Proved.ranked (ok : Proved lib origin g v₀) :
    Ranked lib g.method g.site origin (v₀.rank g) := by
  apply rank_edges
  · intro m r live
    rw [rank,g.valid.2.2.2.1] at live
    obtain ⟨_,rfl,_⟩ := live
    exact Nat.succ_pos _
  intro src dst m t r link prior live
  exact ok.edge ⟨link,prior,rfl,rfl⟩ (link.allowed g.valid.1 g.valid.2.2.2.2) live

theorem LoopBound.Proved.count (ok : Proved machine (enter g.method mem xs) g v₀)
    (visit : VisitedFrame machine point input fuel depth g.method start mem xs post ans stop a path) :
    ((frameEvents point g.method a path).map (·.letter)).count g.letter ≤ 32 :=
  Ranked.bound ok.ranked g.valid.2.1 visit (by rw [rank,g.valid.2.2.1]; rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
