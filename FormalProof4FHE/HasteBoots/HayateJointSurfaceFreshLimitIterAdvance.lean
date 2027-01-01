module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterService

@[expose] public section
/-! Read the actual next invocation and the resulting iterator writeback. -/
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

def DigestIter.Left (it : DigestIter) (mem : Heap) (r : Nat) :=
  ∃ a j n, mem (.localSlot it.slot) = it.state a j n ∧ n - j ≤ r

def DigestIter.Test (it : DigestIter) (mem : Heap) (r : Nat) :=
  mem (.localSlot (it.slot+1)) = .data it.option (some 0) [] ∨
    ∃ s, r = s + 1 ∧ it.Left mem s

def DigestIter.bound (it : DigestIter) : LoopBound :=
  ⟨it.Left,it.Test,it.Left⟩

structure IterMethods (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  advance : ∀ (it : DigestIter) x mem req ans y,
    lib.foreign it.loop.method it.head x mem req = some (ans,y) →
    it.advance mem req.values = some ans
  active : ∀ (it : DigestIter) j, it.active j = true →
    ImportAt lib it.loop.method j false [it.slot]

theorem DigestIter.wired (it : DigestIter) (mem : Heap) :
    Wired it.loop.method it.head mem [Parents.localPointer it.slot] [it.slot] := by
  cases it <;> exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩

theorem IterMethods.writes (methods₀ : IterMethods lib)
    (run : Transition lib it.loop.method it.head mem after)
    (held : mem (.localSlot it.slot) = it.state addr j n) :
    ∃ m out, effects m [Parents.localPointer it.slot] (it.nextReply addr j n).changes = some out ∧
      after = replace out (.localSlot (it.slot+1)) (it.nextReply addr j n).value := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := run
  obtain ⟨r,event,_,sent,placed,_⟩ := Loop.produced it.certified.2.1 valid here
  obtain ⟨args,kept⟩ := (it.wired p.mem).live valid here event
  have called := valid.called
  rw [event] at called
  obtain ⟨_,call⟩ := called.visible
  have stored := call.changed
  have ret := methods₀.advance it _ _ _ _ _ sent
  rw [args,DigestIter.advance_eq (it := it) ((kept.slot_eq List.mem_cons_self).trans held)] at ret
  rw [args,←Option.some.inj ret] at stored
  rw [←Option.some.inj ret] at placed
  exact ⟨_,_,stored,placed⟩

theorem IterMethods.step (methods₀ : IterMethods lib)
    (run : Transition lib it.loop.method it.head mem after)
    (live : it.Left mem r) : it.Test after r := by
  obtain ⟨a,j,n,held,le⟩ := live
  obtain ⟨m,out,wrote,eq⟩ := methods₀.writes run held
  rw [eq]
  rw [DigestIter.nextReply] at wrote ⊢
  split at wrote
  · rename_i some
    rw [ite_eq_left some]
    have written : replace m (.localSlot it.slot) (it.state a (j+1) n) =
        out := Option.some.inj wrote
    rw [←written]
    refine .inr ⟨r-1,by omega,a,j+1,n,?_,by omega⟩
    exact (away (by simp)).trans (root_eq ..)
  rename_i none
  rw [ite_eq_right none]
  exact .inl (root_eq ..)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
