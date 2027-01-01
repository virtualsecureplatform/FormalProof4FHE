module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgEntry

@[expose] public section
/-! Retain the slot count and context slice from wrapper entry to their sole callee. -/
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
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}

def slotPrior : List Nat := [0,2,4,6,8,9,12,16,18,20,22]

def contextPrior : List Nat :=
  [0,2,4,6,10,12,14,18,21,22,25,27,29,31,33,34,37,41,44,46,47,50,52,54,56,59,62,64,
   67,71,73,74,75,77,78,80,82,84,86,88,90]

def stableEntry (i dst : Nat) (keep pcs : List Nat) :=
  decide (i < count) && pcs.contains dst && Parents.backwards i pcs.contains &&
  pcs.all (plainBlock keep i)

set_option maxHeartbeats 18000000 in
theorem stable_fields :
    stableEntry 22 22 [4] slotPrior = true ∧
    stableEntry 90 90 [4] contextPrior = true := by decide +kernel

structure SourceStorage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  count : ∀ j ∈ slotPrior, ImportAt lib 22 j false [4]
  slice : ∀ j ∈ contextPrior, ImportAt lib 90 j false [4]

theorem stable_entry {pcs : List Nat} (prior : Before lib i dst origin mem)
    (clean : lib.cleanup = Parents.discard)
    (safe : ∀ j ∈ pcs, ImportAt lib i j false keep)
    (ok : stableEntry i dst keep pcs = true) :
    Loop.Wiring.Kept keep origin mem := by
  simp only [stableEntry,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨top,stop⟩,closed⟩,stable⟩ := ok
  apply prior.kept closed top stop
  intro j x y inside _ tr
  have member := List.contains_iff_mem.mp inside
  obtain ⟨check,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable j member)
  exact (shield_transition tr (safe _ member) clean (no_loans loans) check).kept

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
