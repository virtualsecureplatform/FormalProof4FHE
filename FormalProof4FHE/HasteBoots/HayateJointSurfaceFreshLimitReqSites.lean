module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterSlices

@[expose] public section
/-! Check the issue_requests edges, separating the transcript loan and the index update. -/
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

def issueSlots := [1,4,7]

def issueActive (j : Nat) :=
  let part := DigestLoop.requests.part j
  decide (part ≠ .setup ∧ part ≠ .closed)

def issueEdge (src dst : Nat) :=
  match DigestLoop.requests.part src, DigestLoop.requests.part dst with
  | .setup, .head => src == 0
  | .head, .test => src == 1
  | .test, .ready => src == 3 && dst == 4
  | .past, .head => src == 39
  | .head, .head | .ready, .ready | .ready, .past | .past, .past =>
    issueActive src && shieldBlock issueSlots 86 src &&
      (src == 15 || (mutableAt 86 src).all List.isEmpty)
  | _, _ => true

theorem issue_edges : edgeChecks 86 issueEdge = true := by decide +kernel

theorem LoopEdge.issueCheck (edge : LoopEdge lib origin .requests src dst mem after part part') :
    issueEdge src dst = true :=
  edge.toOnEdge.allowed DigestLoop.requests.valid.1 issue_edges

def issueLength : PureFn := fun _ xs =>
  match xs with
  | [.pointer _ (some n)] => if n < 2^64 then some (.bits n) else none
  | _ => none

structure RequestMethods (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  localSlots : ∀ j, issueActive j = true → ImportAt lib 86 j false issueSlots
  slice : ReadOnlyAt lib 86 13 derefVec
  length : ReadOnlyAt lib 86 1 issueLength

/-- The request slice and the mutable transcript have different owners.
Only the transcript is a mutable argument to bind. -/
structure RequestView (mem : Heap) (tx ℓ size : Nat) : Prop where
  transcript : mem (.localSlot 1) = txCell tx
  requests : mem (.localSlot 4) = .pointer (.root (.allocation ℓ)) (some size)
  distinct : tx ≠ ℓ
  small : size ≤ 32

structure RequestIndex (mem : Heap) (tx ℓ size j : Nat) : Prop extends
    RequestView mem tx ℓ size where
  index : mem (.localSlot 7) = .bits j

theorem RequestView.base (live : RequestView mem tx ℓ size) : atRow 4 ℓ mem := by
  rw [atRow,live.requests]
  rfl

theorem RequestIndex.held (live : RequestIndex mem tx ℓ size j)
    (safe : RowKept issueSlots ℓ mem after) : RequestIndex after tx ℓ size j :=
  ⟨⟨(safe.slot_eq (by decide)).trans live.transcript,
    (safe.slot_eq (by decide)).trans live.requests,live.distinct,live.small⟩,
    (safe.slot_eq (by decide)).trans live.index⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
