module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterator

@[expose] public section
/-! Instantiate next for the slot range, enumerated sources and plain source slices. -/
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
variable {it : DigestIter} {addr : Addr} {bound : Nat}

def DigestIter.state : DigestIter → Addr → Nat → Nat → Datum
  | .slots, _, j, n => Loop.StdLib.range j n
  | _, a, j, n => Loop.StdLib.iterator a n j

def DigestIter.item : DigestIter → Addr → Nat → Datum
  | .slots, _, j => .bits j
  | .used, a, j => .tuple [.bits j,.pointer (.element a j) none]
  | .contexts, a, j => .pointer (.element a j) none

def DigestIter.nextReply (it : DigestIter) (a : Addr) (j n : Nat) : Reply :=
  if j < n then
    ⟨.data it.option (some 1) [it.item a j],[.update (.arg 0) (it.state a (j+1) n)]⟩
  else ⟨.data it.option (some 0) [],[]⟩

def DigestIter.advance (it : DigestIter) (mem : Heap) : List Datum → Option Reply
  | [.pointer cur none] => do
    let cursor ← cur.load mem
    match it, cursor with
    | .slots, .data 144 none [.bits j,.bits n] => return Loop.StdLib.next j n
    | .used, .tuple [.pointer a (some n),.bits j] => return it.nextReply a j n
    | .contexts, .tuple [.pointer a (some n),.bits j] => return it.nextReply a j n
    | _, _ => none
  | _ => none

theorem DigestIter.slots_next (a : Addr) (j n : Nat) :
    DigestIter.slots.nextReply a j n = Loop.StdLib.next j n := by
  unfold nextReply Loop.StdLib.next
  split <;> rfl

theorem DigestIter.advance_eq (held : mem (.localSlot it.slot) = it.state addr j n) :
    it.advance mem [Parents.localPointer it.slot] = some (it.nextReply addr j n) := by
  rw [Parents.localPointer,advance,Addr.load,held]
  cases it with
  | slots => rw [slots_next]; rfl
  | _ => rfl

theorem DigestIter.reply_admissible (it : DigestIter) (mem : Heap) (xs : List Datum)
    (a : Addr) (j n : Nat) :
    Cells.Admissible mem xs (it.nextReply a j n).changes := by
  rw [nextReply]
  split
  · exact Cells.one (by cases it <;> rfl)
  exact Cells.empty

theorem DigestIter.admissible (ok : it.advance mem xs = some ans) :
    Cells.Admissible mem xs ans.changes := by
  unfold advance at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  · cases ok
    rw [←slots_next (.root (.localSlot 0))]
    exact reply_admissible _ _ _ _ _ _
  all_goals cases ok; exact reply_admissible _ _ _ _ _ _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
