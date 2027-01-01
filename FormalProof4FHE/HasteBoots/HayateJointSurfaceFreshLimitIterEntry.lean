module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterBody

@[expose] public section
/-! Separate the initial slice or range from its construction and consumption. -/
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
open Loop.Wiring.Prelude (Walk)

def DigestIter.Initial : DigestIter → Heap → Prop
  | .slots, m => ∃ n, m (.localSlot 2) = .bits n ∧ n ≤ 32
  | _, m => ∃ a n, m (.localSlot 1) = .pointer a (some n) ∧ n ≤ 32

def DigestIter.prior : DigestIter → List Nat
  | .slots => [0,2]
  | .used => [0,2,4,7]
  | .contexts => [0,2,4]

def iterBack (it : DigestIter) : Incoming
  | 2 => some 0
  | 4 => some 2
  | 6 => some 4
  | 7 => match it with | .used => some 4 | _ => none
  | 8 => some 7
  | _ => none

theorem DigestIter.walk (seen : Before lib it.loop.method it.seed origin mem) :
    Walk lib it.loop.method it.prior origin mem := by
  exact seen.walk (back := iterBack it) (by cases it <;> decide +kernel)
    it.loop.valid.1 (by cases it <;> decide +kernel)

/-- Iterating an iterator preserves it. The slice and enumeration operations
are kept separate because the latter introduces the zero-based ordinal. -/
def intoSelf : PureFn := fun _ xs =>
  match xs with
  | [x] => some x
  | _ => none

def iterSlice : PureFn := fun _ xs => (Loop.StdLib.iter xs).map Reply.value

def enumerateSlice : PureFn := fun _ xs =>
  match xs with
  | [.tuple [.pointer a (some n),.bits 0]] => some (Loop.StdLib.iterator a n 0)
  | _ => none

structure IterSetup (lib : Imports S) : Prop extends IterMethods lib where
  reserve : ImportAt lib 62 0 false [2]
  empty : ImportAt lib 77 0 false [1]
  length : ImportAt lib 91 0 false [1]
  allocate : ImportAt lib 91 2 false [1]
  range : Provides lib 62 2 intoSelf
  iter : Provides lib 77 2 iterSlice
  enumerate : Provides lib 77 4 enumerateSlice
  fromEnum : Provides lib 77 7 intoSelf
  fromSlice : Provides lib 91 4 iterSlice

theorem iter_stable (tr : Transition lib i j mem after) (clean : lib.cleanup = Parents.discard)
    (safe : ImportAt lib i j false [d])
    (loans : (mutableAt i j).all List.isEmpty = true)
    (check : shieldBlock [d] i j = true) :
    after (.localSlot d) = mem (.localSlot d) :=
  (shield_transition tr safe clean (no_loans loans) check).slot List.mem_cons_self

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
