module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterEntry

@[expose] public section
/-! Follow the num_slots word into the range iterator used for slot commitments. -/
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
variable {f : PureFn}

theorem Provides.uniform (fn₀ : Provides lib i j f)
    (tr : Transition lib i j mem after) (loc : producer i j = some (d,k))
    (args : Wired i j mem xs [])
    (pure : ∀ m, f m xs = some w) : after (.localSlot d) = w := by
  obtain ⟨m,_,read⟩ := fn₀.read tr loc args
  exact Option.some.inj (read.symm.trans (pure m))

theorem iter_result (tr : Transition lib i src mem after)
    (no : (source i src).any (fun b => quiet b.exit) = true) :
    resultMem lib.cleanup i src mem = after := by
  obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := tr
  simp only [valid.hit,Option.any_some] at no
  simp only [resultMem,plainStep,valid.hit,Option.bind_eq_bind,Option.bind_some,no,ite_true,
    valid.localRun,←quiet_frame valid.called no,valid.leaves,Option.getD_some]

theorem IterSetup.slot_seed (methods₀ : IterSetup lib)
    (init : DigestIter.slots.Initial origin) : DigestIter.slots.Seeded lib origin := by
  intro mem after prior tr
  obtain ⟨n,start,le⟩ := init
  have route : Walk lib 62 [0,2] origin mem :=
    DigestIter.walk (it := .slots) prior
  obtain ⟨m,first,tail⟩ := route.uncons
  have loaded := (iter_stable first methods₀.clean methods₀.reserve
    (by decide +kernel) (by decide +kernel)).trans start
  have args : Wired 62 2 m [Loop.StdLib.range 0 n] [] := by
    rw [←overwrite loaded]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  have result : mem (.localSlot 5) = Loop.StdLib.range 0 n :=
    methods₀.range.uniform tail.single (k := 157) rfl args (fun _ => rfl)
  refine ⟨.root (.localSlot 0),0,n,?_,le⟩
  rw [←iter_result tr rfl,←overwrite result]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
