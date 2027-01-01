module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitEdges

@[expose] public section
/-! Partition the four extracted control-flow graphs at the iterator and index tests. -/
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

inductive DigestLoop where
  | slots | used | requests | contexts

def DigestLoop.method : DigestLoop → Nat
  | .slots => 62
  | .used => 77
  | .requests => 86
  | .contexts => 91

def DigestLoop.letter : DigestLoop → Nat
  | .slots => 5
  | _ => 1

def DigestLoop.site : DigestLoop → Nat
  | .slots => 19
  | .used => 18
  | .requests => 15
  | .contexts => 12

/-- A successful test reserves one visit. The skip of an unused source
also consumes the reservation, with no charge on that path. -/
inductive LoopPart where
  | setup | head | test | ready | past | closed
  deriving DecidableEq

def DigestLoop.part : DigestLoop → Nat → LoopPart
  | .slots, 0 | .slots, 2 | .slots, 4 => .setup
  | .slots, 7 => .head
  | .slots, 8 => .test
  | .slots, 10 | .slots, 12 | .slots, 14 | .slots, 16 | .slots, 17 | .slots, 18
  | .slots, 19 => .ready
  | .slots, 20 | .slots, 21 | .slots, 22 => .past
  | .used, 0 | .used, 2 | .used, 4 | .used, 7 | .used, 8 => .setup
  | .used, 9 => .head
  | .used, 10 => .test
  | .used, 12 | .used, 15 | .used, 18 => .ready
  | .used, 19 | .used, 21 | .used, 23 | .used, 25 | .used, 26 | .used, 28 | .used, 31
  | .used, 32 | .used, 34 | .used, 35 | .used, 38 | .used, 39 | .used, 41 | .used, 42
  | .used, 43 | .used, 44 | .used, 45 | .used, 46 | .used, 47 | .used, 48 | .used, 49
  | .used, 50 | .used, 51 => .past
  | .requests, 0 => .setup
  | .requests, 1 | .requests, 42 => .head
  | .requests, 3 => .test
  | .requests, 4 | .requests, 7 | .requests, 11 | .requests, 13 | .requests, 15 => .ready
  | .requests, 18 | .requests, 19 | .requests, 20 | .requests, 23 | .requests, 26
  | .requests, 29 | .requests, 30 | .requests, 34 | .requests, 35 | .requests, 39 => .past
  | .contexts, 0 | .contexts, 2 | .contexts, 4 | .contexts, 6 => .setup
  | .contexts, 9 => .head
  | .contexts, 10 => .test
  | .contexts, 12 => .ready
  | .contexts, 14 | .contexts, 15 | .contexts, 16 | .contexts, 19 | .contexts, 21 => .past
  | _,_ => .closed

def LoopPart.allowed (site src : Nat) : LoopPart → LoopPart → Bool
  | _, .closed | .ready, .past => true
  | .setup, .setup | .setup, .head | .head, .test | .test, .ready
  | .head, .head | .past, .head | .past, .past | .ready, .ready => src != site
  | _, _ => false

def DigestLoop.allowed (g : DigestLoop) (src dst : Nat) :=
  LoopPart.allowed g.site src (g.part src) (g.part dst)

set_option maxHeartbeats 12000000 in
theorem DigestLoop.valid (g : DigestLoop) :
    g.method < count ∧ Located g.method g.letter g.site ∧
    g.part 0 = .setup ∧ g.part g.site = .ready ∧ edgeChecks g.method g.allowed = true := by
  cases g <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
