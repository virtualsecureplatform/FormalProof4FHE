module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitRank

@[expose] public section
/-! Check a rank at each normal control-flow edge and transfer it to a recorded run. -/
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

/-- A particular normal edge, retaining its actual heap effects and branch. -/
structure OnEdge (lib : Imports S) (i src dst : Nat) (mem after : Heap) : Prop where
  step : ∃ (p : Passage S) (fuel depth : Nat),
    p.Valid (handler lib fuel depth) lib.cleanup i ∧ p.number = src ∧ p.next = some dst ∧
    p.mem = mem ∧ p.after = after

theorem OnEdge.transition (edge : OnEdge lib i src dst mem after) :
    Transition lib i src mem after := by
  obtain ⟨⟨_,_,_,ok,num,_,eq,eq'⟩⟩ := edge
  exact ⟨_,_,_,ok,num,eq,eq'⟩

def edgeChecks (i : Nat) (test : Nat → Nat → Bool) :=
  (methods i).blocks.all fun block =>
    (outgoing (methods i) block).all fun target =>
      match target with
      | 0 => true
      | t+1 => test block.number t

theorem OnEdge.allowed {test : Nat → Nat → Bool} (edge : OnEdge lib i src dst mem after)
    (top : i < count) (ok : edgeChecks i test = true) : test src dst = true := by
  obtain ⟨⟨p,_,_,valid,rfl,eq,rfl,rfl⟩⟩ := edge
  have here := outgoing_step valid top (by rw [eq]; simp)
  rw [eq] at here
  have checked := List.all_eq_true.mp (List.all_eq_true.mp ok p.code
    (List.mem_of_find?_eq_some valid.project)) _ here
  rwa [(MachineCode.number valid.hit).symm.trans valid.aligned.number]

theorem rank_edges (positive : ∀ mem r, rule j mem r → 0 < r)
    (edge : ∀ src dst mem after r, OnEdge lib i src dst mem after →
      Before lib i src origin mem → rule src mem r →
      ∃ s, (if src = j then 1 else 0) + s ≤ r ∧ rule dst after s) :
    Ranked lib i j origin rule := by
  intro fuel depth p r valid prior live
  cases step : p.next with
  | none =>
    refine ⟨0,?_,fun _ eq => by contradiction⟩
    by_cases hit : p.number = j
    · rw [ite_eq_left hit,Nat.add_zero]
      rw [hit] at live
      exact positive _ _ live
    rw [ite_eq_right hit]
    exact Nat.zero_le _
  | some dst =>
    obtain ⟨s,le,rest⟩ := edge _ dst _ p.after _ ⟨⟨_,_,_,valid,rfl,step,rfl,rfl⟩⟩ prior live
    exact ⟨s,le,fun _ eq => Option.some.inj eq ▸ rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
