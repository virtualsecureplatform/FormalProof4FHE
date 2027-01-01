module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitGraph

@[expose] public section
/-! State the heap obligations of a loop. Returning to the head needs an updated counter. -/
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

structure LoopBound where
  head : Heap → Nat → Prop
  test : Heap → Nat → Prop
  body : Heap → Nat → Prop

def LoopBound.atPart (v : LoopBound) : LoopPart → Heap → Nat → Prop
  | .setup, _, r => r = 32
  | .head, m, r => v.head m r
  | .test, m, r => v.test m r
  | .ready, m, r => ∃ s, r = s+1 ∧ v.body m s
  | .past, m, r => v.body m r
  | .closed, _, _ => True

def LoopBound.rank (v : LoopBound) (g : DigestLoop) (j : Nat) := v.atPart (g.part j)

structure LoopEdge (lib : Imports S) (origin : Heap) (g : DigestLoop) (src dst : Nat)
    (mem after : Heap) (part part' : LoopPart) : Prop
    extends OnEdge lib g.method src dst mem after where
  history : Before lib g.method src origin mem
  here : g.part src = part
  next : g.part dst = part'

/-- The back edge from an explicit index loop has to account for the
increment. Iterator loops already consumed the element at the test. -/
structure LoopBound.Proved (lib : Imports S) (origin : Heap) (g : DigestLoop)
    (v : LoopBound) : Prop where
  seed : ∀ {src dst m t}, LoopEdge lib origin g src dst m t .setup .head → v.head t 32
  carry : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .head .head →
    v.head m r → v.head t r
  step : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .head .test →
    v.head m r → v.test t r
  accept : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .test .ready →
    v.test m r → ∃ s, r = s+1 ∧ v.body t s
  before : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .ready .ready →
    v.body m r → v.body t r
  charge : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .ready .past →
    v.body m r → v.body t r
  after : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .past .past →
    v.body m r → v.body t r
  back : ∀ {src dst m t r}, LoopEdge lib origin g src dst m t .past .head →
    v.body m r → v.head t r

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
