module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqGuard

@[expose] public section
/-! Recover the 64-bit wrapping increment, prove it cannot wrap, and restore the head invariant. -/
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

theorem issue_increment (ops : Locals 86 39 mem after)
    (index : mem (.localSlot 7) = .bits j) (small : j+1 < 2^64) :
    after (.localSlot 7) = .bits (j+1) := by
  apply ops.extract (lo := 7) (len := 1) index (by decide +kernel)
  intro m cell
  rw [←Visitor.bump_eq small,←overwrite cell]
  rfl

theorem RequestMethods.back (methods₀ : RequestMethods lib)
    (tr : Transition lib 86 39 mem after) (live : issueBody tx ℓ size mem r) :
    issueHead tx ℓ size after r := by
  obtain ⟨j,ok,lt,budget⟩ := live
  have small : j+1 < 2^64 := by omega
  obtain ⟨_,ops,held⟩ := ImportAt.exit (methods₀.localSlots 39 rfl)
    methods₀.clean tr (by decide +kernel)
  have front := ops.kept (keep := [1,4]) (by decide +kernel)
  have same := front.trans (held.thin (other := [1,4]) (by decide))
  refine ⟨j+1,⟨⟨(same.slot_eq (by decide)).trans ok.transcript,
    (same.slot_eq (by decide)).trans ok.requests,ok.distinct,ok.small⟩,?_⟩,lt,budget⟩
  exact (held.slot_eq (by decide)).trans (issue_increment ops ok.index small)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
