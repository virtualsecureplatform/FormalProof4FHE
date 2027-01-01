module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqBack

@[expose] public section
/-! Bound all bindings in a reached request-issuance frame, including early exits. -/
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

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}

theorem RequestMethods.verified (methods₀ : RequestMethods lib)
    (init : RequestView origin tx ℓ size) :
    LoopBound.Proved lib origin .requests (issueBound tx ℓ size) := by
  constructor
  · intro src dst m t edge
    have loc := edge.issueCheck
    simp only [issueEdge,edge.here,edge.next,beq_iff_eq] at loc
    subst src
    exact RequestMethods.zero init edge.history edge.transition
  · intro src dst m t r edge live
    have loc := edge.issueCheck
    rw [issueEdge,edge.here,edge.next] at loc
    obtain ⟨j,index,le,budget⟩ := show issueHead tx ℓ size m r from live
    exact ⟨j,methods₀.stable edge.transition edge.history index loc,le,budget⟩
  · intro src dst m t r edge live
    have loc := edge.issueCheck
    simp only [issueEdge,edge.here,edge.next,beq_iff_eq] at loc
    subst src
    exact methods₀.test edge.transition live
  · intro src dst m t r edge live
    have loc := edge.issueCheck
    simp only [issueEdge,edge.here,edge.next,Bool.and_eq_true,beq_iff_eq] at loc
    obtain ⟨rfl,rfl⟩ := loc
    exact methods₀.accept edge.toOnEdge live
  case back =>
    intro src dst m t r edge live
    have loc := edge.issueCheck
    simp only [issueEdge,edge.here,edge.next,beq_iff_eq] at loc
    subst src
    exact methods₀.back edge.transition live
  all_goals
    intro src dst m t r edge live
    have loc := edge.issueCheck
    rw [issueEdge,edge.here,edge.next] at loc
    obtain ⟨j,index,le,budget⟩ := show issueBody tx ℓ size m r from live
    exact ⟨j,methods₀.stable edge.transition edge.history index loc,le,budget⟩

def RequestInitial (m : Heap) := ∃ tx ℓ size, RequestView m tx ℓ size

theorem RequestMethods.count (methods₀ : RequestMethods machine)
    (init : ∀ {start mem xs ans stop a}, Reach machine point input 86
      start mem xs ans stop a → RequestInitial (enter 86 mem xs)) :
    BoundedCalls machine point input 86 1 32 := by
  intro _ _ _ _ _ _ _ _ _ _ visit
  obtain ⟨_,_,_,live⟩ := init visit.1
  exact LoopBound.Proved.count (g := .requests) (methods₀.verified live) visit

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
