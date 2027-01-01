module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitIterRange

@[expose] public section
/-! The source and context loops start with their input slice lengths and zero ordinal. -/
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

theorem slice_iterator (sent : xs[0]? = some (.pointer addr (some n)))
    (ok : iterSlice mem xs = some w) : w = Loop.StdLib.iterator addr n 0 := by
  obtain ⟨ans,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold Loop.StdLib.iter at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,Option.some.injEq,Datum.pointer.injEq] at sent
  obtain ⟨rfl,eq⟩ := sent
  cases eq
  cases read
  rfl

theorem used_slice (ops : Locals 77 2 mem after)
    (live : mem (.localSlot 1) = .pointer addr (some n)) :
    after (.localSlot 9) = .pointer addr (some n) :=
  ops.slice (lo := 6) (a := 64718) (b := 40771) (c := 533) (e := 64723) live
    (by decide +kernel) rfl

theorem IterSetup.used_seed (methods₀ : IterSetup lib)
    (init : DigestIter.used.Initial origin) : DigestIter.used.Seeded lib origin := by
  intro mem after prior tr
  obtain ⟨a,n,start,le⟩ := init
  have route : Walk lib 77 [0,2,4,7] origin mem :=
    DigestIter.walk (it := .used) prior
  obtain ⟨m,first,tail⟩ := route.uncons
  obtain ⟨m',iter,tail⟩ := tail.uncons
  obtain ⟨m'',enum,tail⟩ := tail.uncons
  have loaded := (iter_stable first methods₀.clean methods₀.empty
    (by decide +kernel) (by decide +kernel)).trans start
  obtain ⟨_,_,_,ops,_,sent,read⟩ := methods₀.iter.arguments (keep := []) iter
    (d := 8) (fn := 2370) (by decide +kernel) (by decide +kernel)
  have step := slice_iterator
    ((sent 0 9 rfl).trans (congrArg some (used_slice ops loaded))) read
  have args : Wired 77 4 m' [Loop.StdLib.iterator a n 0] [] := by
    rw [←overwrite step]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  have paired : m'' (.localSlot 7) = Loop.StdLib.iterator a n 0 :=
    methods₀.enumerate.uniform enum (d := 7) (k := 2373)
      (by decide +kernel) args (fun _ => rfl)
  have send : Wired 77 7 m'' [Loop.StdLib.iterator a n 0] [] := by
    rw [←overwrite paired]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  have result : mem (.localSlot 6) = Loop.StdLib.iterator a n 0 :=
    methods₀.fromEnum.uniform tail.single (d := 6) (k := 2374)
      (by decide +kernel) send (fun _ => rfl)
  refine ⟨a,0,n,?_,le⟩
  rw [←iter_result tr rfl,←overwrite result]
  rfl

theorem IterSetup.contexts_seed (methods₀ : IterSetup lib)
    (init : DigestIter.contexts.Initial origin) : DigestIter.contexts.Seeded lib origin := by
  intro mem after prior tr
  obtain ⟨a,n,start,le⟩ := init
  have route : Walk lib 91 [0,2,4] origin mem :=
    DigestIter.walk (it := .contexts) prior
  obtain ⟨m,first,tail⟩ := route.uncons
  obtain ⟨m',allocate,tail⟩ := tail.uncons
  have size := (iter_stable first methods₀.clean methods₀.length
    (by decide +kernel) (by decide +kernel)).trans start
  have loaded := (iter_stable allocate methods₀.clean methods₀.allocate
    (by decide +kernel) (by decide +kernel)).trans size
  have args : Wired 91 4 m' [.pointer a (some n)] [] := by
    rw [←overwrite loaded]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  have result : mem (.localSlot 5) = Loop.StdLib.iterator a n 0 :=
    methods₀.fromSlice.uniform (w := Loop.StdLib.iterator a n 0)
      tail.single (d := 5) (k := 3323) (by decide +kernel) args (fun _ => rfl)
  refine ⟨a,0,n,?_,le⟩
  rw [←iter_result tr rfl,←overwrite result]
  rfl

theorem IterSetup.ready (methods₀ : IterSetup lib) (init : it.Initial origin) :
    LoopBound.Proved lib origin it.loop it.bound := by
  apply methods₀.proof
  cases it with
  | slots => exact methods₀.slot_seed init
  | used => exact methods₀.used_seed init
  | contexts => exact methods₀.contexts_seed init

theorem IterSetup.count (methods₀ : IterSetup machine)
    (init : ∀ {start mem xs ans stop a}, Reach machine point input it.loop.method
      start mem xs ans stop a → it.Initial (enter it.loop.method mem xs)) :
    BoundedCalls machine point input it.loop.method it.loop.letter 32 := by
  intro _ _ _ _ _ _ _ _ _ _ visit
  exact (methods₀.ready (init visit.1)).count visit

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
