module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterAdvance

@[expose] public section
/-! Exclude the exhausted branch at the first source or slot and preserve its iterator. -/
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

theorem OnEdge.plain (edge : OnEdge lib i src dst mem after)
    (no : (source i src).any (fun b => quiet b.exit) = true) :
    plainStep lib.cleanup i src mem = some (some dst,after) := by
  obtain ⟨⟨p,_,_,valid,rfl,loc,rfl,rfl⟩⟩ := edge
  simp only [valid.hit,Option.any_some] at no
  simp only [plainStep,valid.hit,Option.bind_eq_bind,Option.bind_some,no,ite_true,valid.localRun,
    ←quiet_frame valid.called no,valid.leaves,loc]

theorem IterMethods.test_pass (methods₀ : IterMethods lib)
    (edge : OnEdge lib it.loop.method it.test it.first mem after)
    (live : it.Test mem r) :
    ∃ s, r = s+1 ∧ it.Left after s := by
  have run := edge.plain (by cases it <;> rfl)
  rcases live with empty | ⟨s,rfl,a,j,n,hold,le⟩
  · have miss : (plainStep lib.cleanup it.loop.method it.test mem).map Prod.fst =
        some (some (it.first-1)) := by
      rw [←overwrite empty]
      cases it <;> rfl
    rw [run,Option.map_some,Option.some.injEq,Option.some.injEq] at miss
    cases it <;> contradiction
  have kept : after (.localSlot it.slot) = mem (.localSlot it.slot) := by
    have check := it.certified.2.2
    have protectedSlot : ImportAt lib it.loop.method it.test false [it.slot] := by
      intro _ _ _ _ _ issued
      obtain ⟨_,_,_,_,⟨_,_,hit,_,op⟩,_⟩ := issued
      have no : (source it.loop.method it.test).any (fun b => quiet b.exit) = true :=
        by cases it <;> rfl
      rw [hit,Option.any_some,op] at no
      contradiction
    exact (shield_transition edge.transition protectedSlot methods₀.clean
      (no_loans check.2) check.1).slot List.mem_cons_self
  exact ⟨_,rfl,a,j,n,kept.trans hold,le⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
