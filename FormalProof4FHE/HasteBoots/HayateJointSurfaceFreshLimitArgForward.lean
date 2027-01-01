module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgKeep

@[expose] public section
/-! Transport the exact word and slice length to the seed frames, including address relocation. -/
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

def SlotCount (mem : Heap) := ∃ n, mem (.localSlot 4) = .bits n ∧ n ≤ 32

def SliceCount (d : Nat) (mem : Heap) :=
  ∃ a n, mem (.localSlot d) = .pointer a (some n) ∧ n ≤ 32

theorem SourceStorage.slots (storage : SourceStorage lib)
    (boundary : SlotCount origin) (sent : Nested lib 22 22 62 origin after) :
    DigestIter.slots.Initial after := by
  obtain ⟨n,cell,le⟩ := boundary
  obtain ⟨mem,prior,send⟩ := sent
  have kept := stable_entry prior storage.clean storage.count stable_fields.1
  obtain ⟨middle,_,_,ops,_,_,args⟩ := send.unpack (keep := []) (by decide +kernel)
  have copy : middle (.localSlot 43) = .bits n :=
    ops.extract (lo := 8) (len := 1) ((kept.slot_eq List.mem_cons_self).trans cell)
      (by decide +kernel) (fun _ word => by rw [←overwrite word]; rfl)
  exact ⟨n,(args 1 43 (by decide +kernel)).trans (congrArg (value push) copy),le⟩

theorem SourceStorage.contexts (storage : SourceStorage lib)
    (boundary : SliceCount 4 origin) (sent : Nested lib 90 90 91 origin after) :
    DigestIter.contexts.Initial after := by
  obtain ⟨a,n,cell,le⟩ := boundary
  obtain ⟨mem,prior,send⟩ := sent
  have kept := stable_entry prior storage.clean storage.slice stable_fields.2
  obtain ⟨middle,_,_,ops,_,_,args⟩ := send.unpack (keep := []) (by decide +kernel)
  have slice := ops.slice (lo := 14) (dst := 90) (a := 76417) (b := 40771) (c := 533)
    (e := 76449) ((kept.slot_eq List.mem_cons_self).trans cell) (by decide +kernel) rfl
  exact ⟨migrate push a,n,(args 0 90 (by decide +kernel)).trans
    (congrArg (value push) slice),le⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
