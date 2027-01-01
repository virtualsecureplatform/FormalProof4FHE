module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitProof

@[expose] public section
/-! Identify the concrete iterator register, option discriminant and branch for each digest loop. -/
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
open HayateRustUllbcStore (away)
variable {r : Nat} {cs : List Change} {w : Datum}

inductive DigestIter where
  | slots | used | contexts

def DigestIter.loop : DigestIter → DigestLoop
  | .slots => .slots
  | .used => .used
  | .contexts => .contexts

def DigestIter.seed : DigestIter → Nat
  | .slots => 4
  | .used => 8
  | .contexts => 6

def DigestIter.head : DigestIter → Nat
  | .slots => 7
  | _ => 9

def DigestIter.test : DigestIter → Nat
  | .slots => 8
  | _ => 10

def DigestIter.first : DigestIter → Nat
  | .slots => 10
  | _ => 12

def DigestIter.slot : DigestIter → Nat
  | .slots => 8
  | .used => 10
  | .contexts => 7

def DigestIter.fn : DigestIter → Nat
  | .slots => 158
  | .used => 2375
  | .contexts => 3324

def DigestIter.option : DigestIter → Nat
  | .slots => 169
  | .used => 1089
  | .contexts => 916

def DigestIter.active (it : DigestIter) (j : Nat) :=
  decide (it.loop.part j = .ready ∨ it.loop.part j = .past)

def DigestIter.check (it : DigestIter) (src dst : Nat) :=
  match it.loop.part src, it.loop.part dst with
  | .setup, .head => src == it.seed
  | .head, .head => false
  | .head, .test => src == it.head
  | .test, .ready => src == it.test && dst == it.first
  | .ready, .ready | .ready, .past | .past, .past | .past, .head =>
    shieldBlock [it.slot] it.loop.method src &&
      (mutableAt it.loop.method src).all List.isEmpty
  | _, _ => true

set_option maxHeartbeats 30000000 in
theorem DigestIter.certified (it : DigestIter) :
    edgeChecks it.loop.method it.check = true ∧
    producer it.loop.method it.head = some (it.slot+1,it.fn) ∧
    shieldBlock [it.slot] it.loop.method it.test = true ∧
    (mutableAt it.loop.method it.test).all List.isEmpty = true := by
  cases it <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
